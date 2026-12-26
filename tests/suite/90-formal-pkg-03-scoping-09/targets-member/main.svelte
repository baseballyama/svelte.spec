<script lang="ts">
	const c: number = 1;
	const o: any = { p: 1 };
	let v: number = 1;
	(o as any).p = 2;
	o!.p = 3;
	(<any>o.p)++;
	[(o.p as any)] = [1];
</script>
