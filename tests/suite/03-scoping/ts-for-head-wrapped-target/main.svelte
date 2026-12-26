<script lang="ts">
	let a: any;
	let out = '';
	for (a! of [1]) out += a;
	for ((a as any) of [2]) out += a;
	for ((a as any) in { a: 1 }) out += a;
	for ((a satisfies any) of [2]) out += a;
</script>

<p>{out}</p>
