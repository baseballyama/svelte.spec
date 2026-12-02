<script module>
	import './setup.js';
</script>

<script>
	let width = $state('?');
	let log = $state([]);
</script>

<div bind:clientWidth={null, (v) => { width = v; log.push(v); }}></div>
<output>{width} {log.length}</output>
