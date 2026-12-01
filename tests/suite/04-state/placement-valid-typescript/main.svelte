<script lang="ts">
	let a = $state<number>(0);
	let b: number[] = $state([]);
	let c = $state(0) as number;
	let d = $state('x')!;
	let e = $state(1) satisfies number;
</script>

<p>{a} {b} {c} {d} {e}</p>
