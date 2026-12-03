<script>
	import { SvelteDate } from 'svelte/reactivity';

	const date = new SvelteDate('2024-02-23T15:00:00Z');
</script>

<output><p>{date.getUTCSeconds()}</p><p>{date.getUTCMinutes()}</p><p>{date.getUTCHours()}</p><p>{date.getTime()}</p><p>{date.toUTCString()}</p></output>

<button onclick={() => date.setUTCSeconds(date.getUTCSeconds() + 1)}>1 second</button>
<button onclick={() => date.setUTCMinutes(date.getUTCMinutes() + 1)}>1 minute</button>
<button onclick={() => date.setUTCHours(date.getUTCHours() + 1)}>1 hour</button>
