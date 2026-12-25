<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	let child;

	export const ops = {
		p0: () => { s0 = 2; },
		p3: () => { s0 = 3; },
		p8: () => { s0 = 3; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b={s0 + 10} />
