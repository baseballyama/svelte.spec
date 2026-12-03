<script>
	import C1 from './C1.svelte';
	let value = $state(2);
	// the assignments of the steps: level 0 is this component, level k the component Ck
	const setters = [];
	const reg = (k, f) => (setters[k] = f);
	reg(0, (v) => (value = v));
	const steps = [[0,"c"],[1,"c"],[1,"b"],[1,"c"]];
	let step = 0;
	const next = () => {
		const [k, v] = steps[step++];
		setters[k](v);
	};
</script>

<output>{JSON.stringify(value)}</output>
<C1 {...{ value: 'spread' }} bind:value {reg} />
<button onclick={next}>next</button>
