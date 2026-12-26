<script>
	import { log, call } from './mock.js';
	import Throws from './Throws.svelte';

	export { log };
</script>

<svelte:boundary>
	{#if true}
		<div
			data-scene="none"
			bind:clientWidth={null, (v) => call('clientWidth', v)}
			bind:clientHeight={null, (v) => call('clientHeight', v)}
			bind:offsetWidth={null, (v) => call('offsetWidth', v)}
			bind:offsetHeight={null, (v) => call('offsetHeight', v)}
			bind:contentRect={null, (v) => call('contentRect', v)}
			bind:contentBoxSize={null, (v) => call('contentBoxSize', v)}
			bind:borderBoxSize={null, (v) => call('borderBoxSize', v)}
			bind:devicePixelContentBoxSize={null, (v) => call('devicePixelContentBoxSize', v)}
		></div>
	{/if}
	<Throws />
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
