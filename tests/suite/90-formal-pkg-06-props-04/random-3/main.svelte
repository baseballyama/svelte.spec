<script>
	import Child from './Child.svelte';

	let s0 = $state(undefined);
	let obj = $state({});
	let child;

	export const ops = {
		p1: () => { delete obj.d; },
		p3: () => { s0 = 2; },
		p5: () => { s0 = null; },
		p8: () => { s0 = null; },
		p10: () => { s0 = undefined; },
		p12: () => { obj.d = 0; },
		p13: () => { s0 = ''; },
		p15: () => { delete obj.d; },
		p17: () => { s0 = undefined; },
		p19: () => { s0 = null; },
		p20: () => { delete obj.d; },
		p21: () => { s0 = ''; },
		p22: () => { s0 = 2; },
		p26: () => { obj.d = 0; },
		p27: () => { s0 = null; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s0} c={s0} {...obj} />
