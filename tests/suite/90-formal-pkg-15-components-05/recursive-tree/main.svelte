<script>
	import Tree from './Tree.svelte';
	let t = $state({ label: 'a', kids: [{ label: 'b', kids: [{ label: 'c', kids: [] }] }, { label: 'd', kids: [] }] });
	let step = 0;
	const steps = [
		() => { t = { label: 'a', kids: [] }; },
		() => { t = { label: 'e', kids: [{ label: 'f', kids: [{ label: 'g', kids: [{ label: 'h', kids: [{ label: 'i', kids: [] }] }] }] }] }; }
	];
</script><output><Tree node={t} /></output><button onclick={() => steps[step++]()}>next</button>