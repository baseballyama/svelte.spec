<script>
	let { a, ...rest } = $props();
	const show = (v) => JSON.stringify(v === undefined ? 'undefined' : typeof v === 'function' ? '[object]' : v);
	const acts = [
		() => { console.log(show(rest.n)); },
		() => { console.log(show(rest.n)); },
		() => { console.log(show("b" in rest)); console.log(show(rest.b)); console.log(show(Object.keys(rest))); },
		() => { console.log(show(rest.n)); }
	];
	export function act() {
		acts.shift()();
	}
</script>

<p>{show(rest.n)}</p>
