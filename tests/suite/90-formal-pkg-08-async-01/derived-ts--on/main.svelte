<script lang="ts">
	const p = Promise.resolve(1);
	const x = $derived((await p) as number);
</script>

<p>x</p>
