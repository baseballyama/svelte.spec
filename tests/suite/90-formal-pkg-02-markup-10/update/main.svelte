<script>
	import Page from './Page.svelte';
	const steps = [
		{ o: { title: 'a', 'data-x': 1, value: 'u' }, v: 1 },
		{ o: { title: 'b', 'data-x': 1, value: 'u', lang: 'l' }, v: 1 },
		{ o: { 'data-x': 2, value: 'w' }, v: 2 }
	];
	let i = 0;
	const props = $state({ ...steps[0], o: { ...steps[0].o } });
	function step() {
		const { o, ...rest } = steps[++i];
		Object.assign(props, rest);
		for (const k in props.o) if (!(k in o)) delete props.o[k];
		Object.assign(props.o, o);
	}
</script>

<output><Page {...props} /></output>
<button onclick={step}>next</button>
