<script>
	import Child from './Child.svelte';

	let s0 = $state('renamed');
	let s1 = $state('string');
	let s2 = $state('other');
	let child;

	export const ops = {
		p5: () => { s0 = 'new'; },
		p6: () => { s1 = 'newer'; },
		p9: () => { s2 = 'changed'; },
	};
	export const childOps = () => child.ops;
</script>

<Child bind:this={child} a={s0} b-c={s1} x={s2} y={s2} z={s2} d="short" {...{ 1: 'numeric', 16: 'hexadecimal' }} />
