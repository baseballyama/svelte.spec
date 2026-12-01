<script lang="ts">
	class A {
		[key: string]: unknown;
	}
	const a = new A();
</script>

<p>{typeof a}</p>
