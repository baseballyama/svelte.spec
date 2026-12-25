<script>
	import Child from './Child.svelte';

	let s0 = $state(1);
	const p0 = $derived.by(() => { const v0 = s0; return v0 % 2; });
	let child;

	export const ops = {
		p0: () => { s0 = 3; },
		p1: () => { s0 = 4; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={p0} />
