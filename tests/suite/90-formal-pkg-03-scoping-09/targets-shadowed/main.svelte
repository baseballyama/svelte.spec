<script lang="ts">
	const c: number = 1;
	const o: any = { p: 1 };
	let v: number = 1;
	function set(c: number) {
		(c as any) = 2;
		[c!] = [3];
	}
	set(1);
</script>
