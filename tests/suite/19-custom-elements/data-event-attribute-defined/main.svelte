<script>
	import './define.js';

	let n = $state(0);
</script>

<ce-t-data-event-attr onfoo={() => n++} onclick={() => (n += 10)} data={n}></ce-t-data-event-attr>
<output>{n}</output>
