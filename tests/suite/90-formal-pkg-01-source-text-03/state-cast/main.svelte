<script module lang="ts">
	let s = $state(1);
	export { s };
</script>

<script lang="ts">
	(s as number) = 2;
</script>

<p>text</p>
