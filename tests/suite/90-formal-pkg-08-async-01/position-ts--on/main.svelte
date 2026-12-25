<script lang="ts">
	const p: Promise<number> = Promise.resolve(1);
</script>

<p title={(await p) as any}>{(await p)!}</p>
