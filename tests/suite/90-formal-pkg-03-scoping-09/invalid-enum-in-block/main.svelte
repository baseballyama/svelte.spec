<script lang="ts">
	let n: number = 1;
</script>

<p title={(() => {
	{
		enum E {
			A
		}
	}
	return 'x';
})()}>{n}</p>
