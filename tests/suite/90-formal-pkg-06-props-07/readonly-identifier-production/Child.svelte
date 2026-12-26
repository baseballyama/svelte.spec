<script>
	let props = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
	const attempt = (f) => { try { f(); } catch (e) { console.log(JSON.stringify(e instanceof TypeError ? 'TypeError' : e.message.split('\n')[0])); } };
	const acts = [
		() => { attempt(() => { props.n = 5; }); console.log(show(props.n)); },
		() => { attempt(() => { props.x = 5; }); console.log(show(props.x)); },
		() => { attempt(() => { props.x++; }); attempt(() => { props.n += 2; }); console.log(show(props.x)); console.log(show(props.n)); },
		() => { attempt(() => { props.new = 1; }); console.log(show("new" in props)); },
		() => { attempt(() => { props.a = 2; }); attempt(() => { props["$$slots"] = 1; }); },
		() => { attempt(() => { props.n = undefined; }); attempt(() => { props.x = undefined; }); }
	];
	export function act() {
		acts.shift()();
	}
</script>

<p>{show(Object.keys(props))}</p>
<p>{show(props.n)}</p>
<p>{show(props.x)}</p>
<p>{show(props.new)}</p>
