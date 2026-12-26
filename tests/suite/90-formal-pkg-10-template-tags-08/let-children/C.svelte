<script>
	import { attempt } from './lib.js';
	let { children, show } = $props();
</script>

<p>{typeof(children)}{#if show}{@render children()}{:else}<i>{attempt(() => children())}</i>{/if}</p>
