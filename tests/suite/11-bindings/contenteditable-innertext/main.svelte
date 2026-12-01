<script module>
	import './setup.js';
</script>

<script>
	let text = $state('a < b');
</script>

<div contenteditable bind:innerText={text}></div>
<output>{text}</output>
