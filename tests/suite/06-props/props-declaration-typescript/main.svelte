<script lang="ts">
	interface Props {
		a: string;
	}

	let { a }: Props = $props();
</script>

<p>{a}</p>
