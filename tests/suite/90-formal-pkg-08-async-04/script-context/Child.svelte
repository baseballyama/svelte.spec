<script>
	import { getContext } from 'svelte';

	// the promises that evaluations wait for: P(n) settles with n
	const waiting = [];
	// the runs of the effects
	const effects = [];

	function P(n) {
		return new Promise((resolve) => waiting.push({ n, resolve }));
	}

	async function f0() {
		let r = 0;
		getContext('key');
		r += await P(1);
		getContext('key');
		return r;
	}

	globalThis.__formal_pkg_08_async_04_script_context = {
		effects,
		resolve(n) {
			const found = waiting.filter((w) => w.n === n);
			for (const w of found) {
				waiting.splice(waiting.indexOf(w), 1);
				w.resolve(n);
			}
			return found.length;
		}
	};

	await f0();
</script>

<p>done</p>
