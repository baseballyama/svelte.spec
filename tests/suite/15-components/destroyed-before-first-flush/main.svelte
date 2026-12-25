<script>
	import { mount, unmount, flushSync } from 'svelte';
	import Child from './Child.svelte';
	let { run } = $props();
	let div;
	run.go = () => {
		unmount(mount(Child, { target: div }));
		console.log('--- ' + div.innerHTML.length);
		const app = mount(Child, { target: div });
		flushSync();
		unmount(app);
	};
</script>

<div bind:this={div}></div>
