<script>
	import Slotted from './Slotted.svelte';
	let last = 1;
</script>

<Slotted>
	<button slot="target">inside {last}</button>
	<div slot="content">Open</div>
</Slotted>
<button class="out" on:click={() => (last = 2)}>outside</button>
