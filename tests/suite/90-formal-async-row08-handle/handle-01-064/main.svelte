<script>
	let s0 = $state(0);
	let s1 = $state(0);
	let s2 = $state(0);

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

	globalThis.__formal_async_row08_handle_handle_01_064 = {
		update(writes) {
			for (const [i, v] of writes) {
				if (i === 0) s0 = v;
				else if (i === 1) s1 = v;
				else if (i === 2) s2 = v;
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

<p><b>{s0}</b><b>{s1}</b><b>{s2}</b></p><svelte:boundary onerror={(e, reset) => onerr(1, e, reset)}><div data-b="1"><svelte:boundary><div data-b="2"><span><b>{await q(1, ((s1 + 2) + 1))}</b></span><svelte:boundary onerror={(e, reset) => onerr(4, e, reset)}><div data-b="4"><b>{(s0 + s1)}</b><b>{await q(0, s2)}</b><svelte:boundary onerror={(e, reset) => onerr(5, e, reset)}><div data-b="5"></div>{#snippet failed(e, reset)}<i data-f="5">f5:{e.message}:{typeof reset}</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p4</i>{/snippet}{#snippet failed(e, reset)}<i data-f="4">f4:{e.message}:{typeof reset}</i>{/snippet}</svelte:boundary></div>{#snippet failed(e, reset)}<i data-f="2">f2:{e.message}:{typeof reset}</i>{/snippet}</svelte:boundary><svelte:boundary><div data-b="3"></div>{#snippet pending()}<i>p3</i>{/snippet}{#snippet failed(e, reset)}<i data-f="3">f3:{e.message}:{typeof reset}</i>{/snippet}</svelte:boundary></div>{#snippet pending()}<i>p1</i>{/snippet}{#snippet failed(e, reset)}<i data-f="1">f1:{e.message}:{typeof reset}</i>{/snippet}</svelte:boundary>
