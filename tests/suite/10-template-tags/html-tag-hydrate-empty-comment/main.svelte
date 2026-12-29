<script>
	let { s } = $props();
	let value = $state(s);
	export const server = [...(globalThis.document?.querySelectorAll('main *') ?? [])];
	export function change() {
		value = '<u>new</u>';
	}
</script>

<div>{@html value}.</div>
