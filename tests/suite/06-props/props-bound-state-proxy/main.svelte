<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';

	const pa = $state({ value: 'parent' });
	const pb = $state({ value: 'b' });

	let a;
	let b;

	$effect(() => {
		const first = mount(Child, { target: a, props: pa });
		const second = mount(Child, { target: b, props: pb });
		return () => {
			unmount(first);
			unmount(second);
		};
	});
</script>

<div bind:this={a}></div>
<div bind:this={b}></div>
<output>{pa.value} {String(pa.other)} {'other' in pa}</output>
