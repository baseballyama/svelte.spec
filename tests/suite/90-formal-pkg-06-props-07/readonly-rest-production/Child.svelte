<script>
	let { a, ...rest } = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
	const attempt = (f) => { try { f(); } catch (e) { console.log(JSON.stringify(e instanceof TypeError ? 'TypeError' : e.message.split('\n')[0])); } };
	const acts = [
		() => { attempt(() => { rest.n = 5; }); console.log(show(rest.n)); },
		() => { attempt(() => { rest.x = 5; }); console.log(show(rest.x)); },
		() => { attempt(() => { rest.x++; }); attempt(() => { rest.n += 2; }); console.log(show(rest.x)); console.log(show(rest.n)); },
		() => { attempt(() => { rest.new = 1; }); console.log(show("new" in rest)); },
		() => { attempt(() => { rest.a = 2; }); attempt(() => { rest["$$slots"] = 1; }); },
		() => { attempt(() => { rest.n = undefined; }); attempt(() => { rest.x = undefined; }); }
	];
	export function act() {
		acts.shift()();
	}
</script>

<p>{show(Object.keys(rest))}</p>
<p>{show(rest.n)}</p>
<p>{show(rest.x)}</p>
<p>{show(rest.new)}</p>
