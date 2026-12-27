<script>
	import Page from './Page.svelte';
	const steps = [
		{ v: ['a', { b: 1, c: 0 }, ['d', 0]] },
		{ v: ['a', { b: 0, c: 1 }, ['d', 0]] },
		{ v: ['', { b: 0, c: 1 }, ['d', 5]] },
		{ v: ['', { b: 0, c: 0 }, [0, '']] },
		{ v: ['z', { b: 1, c: 0 }, [0, '']] }
	];
	let i = 0;
	const props = $state({ v: structuredClone(steps[0].v) });
	/** Give `to` the elements and properties of `from`, in place. */
	function copy(to, from) {
		for (const k in from) {
			if (typeof from[k] === 'object') copy(to[k], from[k]);
			else to[k] = from[k];
		}
	}
	const step = () => copy(props.v, steps[++i].v);
</script>

<output><Page {...props} /></output>
<button onclick={step}>next</button>
