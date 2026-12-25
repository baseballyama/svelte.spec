<script module>
	const d = $derived(1);
	let s = $state(1);
	s = 2;
	export * as d from './other.js';
	export * as s from './other.js';
</script>

<p>text</p>
