<script>
	let d = $derived(1), s = $state(1);
	s = 2;
	export { d, s as t } from './other.js';
</script>

<p>text</p>
