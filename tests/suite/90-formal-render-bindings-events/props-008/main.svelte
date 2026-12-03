<script>
	import C1 from './C1.svelte';
	let value = $state("b");
	// the assignments of the steps: level 0 is this component, level k the component Ck
	const setters = [];
	const reg = (k, f) => (setters[k] = f);
	reg(0, (v) => (value = v));
	const steps = [[0,"b"],[0,"c"],[1,"c"],[0,"a"],[0,1],[1,"b"]];
	let step = 0;
	const next = () => {
		const [k, v] = steps[step++];
		setters[k](v);
	};
</script>

<output>{JSON.stringify(value)}</output>
<C1 bind:value {...{ value: 'spread' }} {reg} />
<button onclick={next}>next</button>
