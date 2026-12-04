<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let d0 = $derived(((s0 ? s0 : s1) + s0));

	const pending = [];
	const calls = [];

	function q(j, request) {
		const key = `${j}:${request}`;
		return new Promise((resolve, reject) => pending.push({ key, resolve, reject }));
	}

	// a call of `onerror`: the boundary, the message of the error, the type of the second argument,
	// whether the content of the boundary is still in the DOM, whether its failed snippet is
	function onerr(B, e, reset) {
		calls.push([B, e.message, typeof reset, document.querySelector(`[data-b="${B}"]`) !== null, document.querySelector(`[data-f="${B}"]`) !== null, e instanceof TypeError]);
	}

	globalThis.__formal_async_row08_handle_handle_01_018 = {
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				else if (i === 1) s1 = v;
			}
		},
		pending,
		calls,
		resolve(key, value) {
			const hits = pending.filter((p) => p.key === key);
			for (const p of hits) {
				pending.splice(pending.indexOf(p), 1);
				if (value < 0) p.reject(new Error(String(value)));
				else p.resolve(value);
			}
			return hits.length;
		}
	};
</script>

<p><b>{s0}</b><b>{s1}</b></p><svelte:boundary><div data-b="1"><b>{await q(0, ((s0 + s0) + 1))}</b><svelte:boundary><div data-b="2"><b>{(d0 ? d0 : d0)}</b><svelte:boundary onerror={(e, reset) => onerr(4, e, reset)}><div data-b="4"></div>{#snippet pending()}<i>p4</i>{/snippet}</svelte:boundary></div></svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}{#snippet failed(e, reset)}<i data-f="1">f1:{e.message}:{typeof reset}</i>{/snippet}</svelte:boundary><svelte:boundary onerror={(e, reset) => onerr(3, e, reset)} failed={false}><div data-b="3"><svelte:boundary onerror={(e, reset) => onerr(5, e, reset)} failed={null}><div data-b="5"></div></svelte:boundary></div></svelte:boundary>
