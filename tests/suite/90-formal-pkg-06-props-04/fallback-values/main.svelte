<script>
	import Child from './Child.svelte';

	let s0 = $state();
	let child;

	export const ops = {
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={null} b={0} c="" d={false} e={s0} g={null} h={s0} />
