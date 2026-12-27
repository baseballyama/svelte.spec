<script>
	import { resolve } from '$app/paths';

	let { data } = $props();

	/** the report, whose shape is checked where it is read @type {any} */
	const report = $derived(data.coverage);

	/**
	 * Normalizes the coverage report written by tools/coverage.js. Accepted shapes:
	 *   { requirements: { [id]: string[] | { tests: string[] } } }
	 *   { requirements: [{ id, tests }] }
	 *   { [id]: string[] }
	 * @param {any} raw
	 * @returns {{ id: string, tests: string[] }[]}
	 */
	function normalize(raw) {
		if (!raw || typeof raw !== 'object') return [];
		const reqs = raw.requirements ?? raw;
		/** @param {any} v */
		const tests = (v) => (Array.isArray(v) ? v : Array.isArray(v?.tests) ? v.tests : []).map(String);
		if (Array.isArray(reqs)) return reqs.map((r) => ({ id: String(r.id), tests: tests(r) }));
		return Object.entries(reqs)
			.filter(([, v]) => Array.isArray(v) || (v && typeof v === 'object' && 'tests' in v))
			.map(([id, v]) => ({ id, tests: tests(v) }));
	}

	/** coverage rows, plus every requirement in the spec that the report does not mention */
	const rows = $derived.by(() => {
		const list = normalize(report);
		const seen = new Set(list.map((r) => r.id));
		for (const id of Object.keys(data.req_chapters ?? {})) {
			if (!seen.has(id)) list.push({ id, tests: [] });
		}
		return list.sort((a, b) => a.id.localeCompare(b.id));
	});
	const covered = $derived(rows.filter((r) => r.tests.length > 0).length);

	/** @type {{ severity?: string, type?: string, id?: string, file?: string, line?: number, message?: string }[]} */
	const problems = $derived(Array.isArray(report?.problems) ? report.problems : []);
	const generated = $derived(typeof report?.generated === 'string' ? report.generated : null);

	let filter = $state('');
	let uncovered_only = $state(false);
	const shown = $derived(
		rows.filter(
			(r) => (!uncovered_only || r.tests.length === 0) && (!filter || r.id.includes(filter) || r.tests.some((t) => t.includes(filter)))
		)
	);

	/** @param {string} id */
	function req_href(id) {
		const slug = data.req_chapters?.[id];
		return slug ? `${resolve('/[chapter]', { chapter: slug })}#req-${id}` : undefined;
	}
</script>

<svelte:head>
	<title>Coverage · Svelte 5 Language Specification</title>
</svelte:head>

<main class="page">
	<h1>Requirement coverage</h1>
	{#if !data.coverage}
		<p>
			No coverage report is available. Run <code>pnpm coverage</code> to generate <code>src/lib/generated/coverage.json</code>, then rebuild
			the site.
		</p>
	{:else}
		<p class="coverage-summary">
			<strong>{covered}</strong> of <strong>{rows.length}</strong> requirements are covered by at least one conformance test{#if rows.length > 0}{' '}({Math.round(
					(covered / rows.length) * 1000
				) / 10}%){/if}.
		</p>
		{#if generated}
			<p class="coverage-generated">Report generated {generated}.</p>
		{/if}
		{#if problems.length > 0}
			<details class="problems">
				<summary>{problems.length} problem{problems.length === 1 ? '' : 's'} reported by <code>pnpm coverage</code></summary>
				<ul>
					{#each problems as p, i (i)}
						<li class="problem-{p.severity ?? 'info'}">
							<span class="tag">{p.severity ?? 'info'}</span>
							{p.message ?? p.type}
							{#if p.file}<a href="{data.repo}/blob/main/{p.file}{p.line ? `#L${p.line}` : ''}">
									<code>{p.file}{p.line ? `:${p.line}` : ''}</code>
								</a>{/if}
						</li>
					{/each}
				</ul>
			</details>
		{/if}
		<div class="coverage-controls">
			<label>Filter <input type="search" bind:value={filter} placeholder="requirement or test" /></label>
			<label><input type="checkbox" bind:checked={uncovered_only} /> Uncovered only</label>
		</div>
		<div class="table-wrap">
			<table class="coverage">
				<thead>
					<tr><th scope="col">Requirement</th><th scope="col">Tests</th></tr>
				</thead>
				<tbody>
					{#each shown as row (row.id)}
						{const href = $derived(req_href(row.id))}
						<tr class={{ uncovered: row.tests.length === 0 }}>
							<td>
								{#if href}<a {href}><code>{row.id}</code></a>{:else}<code>{row.id}</code>{/if}
							</td>
							<td>
								{#if row.tests.length === 0}
									<span class="missing">none</span>
								{:else}
									<ul class="test-list">
										{#each row.tests as test (test)}
											<li>
												<a href="{data.repo}/tree/main/{test.startsWith('tests/') ? test : `tests/suite/${test}`}"><code>{test}</code></a>
											</li>
										{/each}
									</ul>
								{/if}
							</td>
						</tr>
					{/each}
				</tbody>
			</table>
		</div>
	{/if}
</main>
