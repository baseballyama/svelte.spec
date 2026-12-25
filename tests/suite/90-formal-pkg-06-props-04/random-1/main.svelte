<script>
	import Child from './Child.svelte';

	let s0 = $state(undefined);
	let obj = $state({});
	let child;

	export const ops = {
		p0: () => { delete obj.d; },
		p1: () => { delete obj.d; },
		p2: () => { s0 = undefined; },
		p3: () => { delete obj.d; },
		p4: () => { s0 = null; },
		p5: () => { delete obj.d; },
		p6: () => { obj.d = undefined; },
		p7: () => { s0 = 0; },
		p10: () => { s0 = 1; },
		p11: () => { delete obj.d; },
		p12: () => { s0 = 0; },
		p13: () => { s0 = 0; },
		p14: () => { s0 = 0; },
		p17: () => { s0 = 1; },
		p19: () => { delete obj.d; },
		p20: () => { s0 = null; },
		p21: () => { s0 = 1; },
		p23: () => { s0 = null; },
		p24: () => { obj.d = ''; },
		p25: () => { delete obj.d; },
		p28: () => { obj.d = 0; },
		p30: () => { delete obj.d; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s0} c={s0} {...obj} />
