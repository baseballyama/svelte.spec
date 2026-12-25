<script module lang="ts">
	let s = $state(1);
	export { s };
</script>

<script lang="ts">
	s!++;
</script>

<p>text</p>
