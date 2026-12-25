<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let obj = $state({});
	let child;

	export const ops = {
		p2: () => { delete obj.d; },
		p3: () => { obj.d = 2; },
		p5: () => { s0 = 2; },
		p7: () => { s0 = 1; },
		p8: () => { obj.d = undefined; },
		p9: () => { s0 = ''; },
		p10: () => { s0 = ''; },
		p12: () => { s0 = 1; },
		p13: () => { s0 = 2; },
		p16: () => { s0 = 2; },
		p19: () => { delete obj.d; },
		p20: () => { s0 = undefined; },
		p21: () => { delete obj.d; },
		p23: () => { s0 = undefined; },
		p25: () => { s0 = 2; },
		p26: () => { delete obj.d; },
		p27: () => { delete obj.d; },
		p31: () => { s0 = 2; },
		p34: () => { s0 = undefined; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s0} c={s0} {...obj} />
