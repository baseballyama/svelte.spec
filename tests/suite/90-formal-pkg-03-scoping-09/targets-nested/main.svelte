<script lang="ts">
	const c: number = 1;
	const o: any = { p: 1 };
	let v: number = 1;
	(<any>(c as unknown)!) = 2;
</script>
