<script module>
	import './setup.js';
</script>

<script>
	let rect = $state('?');
	let content = $state('?');
	let border = $state('?');
	let device = $state('?');
</script>

<div
	id="a"
	bind:contentRect={rect}
	bind:contentBoxSize={content}
	bind:borderBoxSize={border}
	bind:devicePixelContentBoxSize={device}
></div>
<output>{JSON.stringify([rect, content, border, device])}</output>
