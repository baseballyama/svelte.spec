<script>
	import { events, log, show } from './page.svelte.js';
	import A from './A.svelte';
	import B from './B.svelte';

	export const page = events;
</script>

{#if show.A}<A />{/if}
{#if show.B}<B />{/if}

<div data-n="a" onclick={function (...args) { log('a onclick', this, args); }}>
	<div data-n="b" onclick={function (...args) { log('b onclick', this, args); }}></div>
</div>
