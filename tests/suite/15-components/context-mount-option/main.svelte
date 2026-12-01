<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	let host;
	let report = $state('');

	function go() {
		const context = new Map([['given', 'from mount']]);
		mount(Child, { target: host, context });
		report = `${context.has('added')}`;
	}
</script>

<button onclick={go}>go</button>
<div bind:this={host}></div>
<output>{report}</output>
