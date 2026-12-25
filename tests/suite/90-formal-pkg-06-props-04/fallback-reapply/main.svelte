<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let child;

	export const ops = {
		p0: () => { s0 = undefined; },
		p4: () => { s0 = 0; },
		p5: () => { s0 = undefined; },
		p6: () => { s0 = null; },
		p7: () => { s0 = undefined; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s0} c={s0} />
