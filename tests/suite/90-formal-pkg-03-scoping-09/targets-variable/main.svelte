<script lang="ts">
	const c: number = 1;
	const o: any = { p: 1 };
	let v: number = 1;
	(v as any) = 1;
	(<any>v)++;
	[v!, { a: v as any }.a] = [1, 2];
</script>
