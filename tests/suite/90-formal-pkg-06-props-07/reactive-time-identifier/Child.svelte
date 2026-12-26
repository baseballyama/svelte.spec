<script>
	let props = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
	const acts = [
		() => { console.log(show(props.n)); },
		() => { console.log(show(props.n)); },
		() => { console.log(show("b" in props)); console.log(show(props.b)); console.log(show(Object.keys(props))); },
		() => { console.log(show(props.n)); }
	];
	export function act() {
		acts.shift()();
	}
</script>

<p>{show(props.n)}</p>
