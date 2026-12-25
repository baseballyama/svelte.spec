<script>
	let a = $state(0);
	let b = $state.raw(0);
	let c = $derived(1);
	let d = $derived.by(() => 1);
	let { e, ...f } = $props();
	let { g } = $state({ g: 1 });
	export function set() {
		a = b = c = d = e = g = 1;
	}
</script>

{a}{b}{c}{d}{e}{f.x}{g}
