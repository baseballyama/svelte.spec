<script>
	import { mount, unmount } from 'svelte';
	import Child from './Child.svelte';
	let host;
	let instance;
	let result = $state('');
</script>

<button onclick={() => (instance = mount(Child, { target: host }))}>mount</button>
<button onclick={() => { const p = unmount(instance); result = String(p instanceof Promise); console.log('unmounted'); }}>unmount</button>
<div bind:this={host}><span>keep</span></div>
<output>{result}</output>
