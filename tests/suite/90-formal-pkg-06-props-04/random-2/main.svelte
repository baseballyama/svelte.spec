<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let obj = $state({});
	let child;

	export const ops = {
		p1: () => { s0 = null; },
		p2: () => { s0 = null; },
		p3: () => { s0 = 2; },
		p4: () => { obj.d = ''; },
		p6: () => { s0 = undefined; },
		p7: () => { obj.d = 0; },
		p8: () => { s0 = 0; },
		p12: () => { delete obj.d; },
		p15: () => { obj.d = undefined; },
		p18: () => { delete obj.d; },
		p19: () => { obj.d = 2; },
		p20: () => { delete obj.d; },
		p21: () => { obj.d = 0; },
		p24: () => { obj.d = 2; },
		p25: () => { delete obj.d; },
		p26: () => { s0 = 0; },
		p27: () => { s0 = null; },
		p28: () => { delete obj.d; },
		p29: () => { s0 = 2; },
		p30: () => { s0 = 0; },
		p31: () => { s0 = null; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s0} c={s0} {...obj} />
