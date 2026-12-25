<svelte:options runes={true} />

<script module>
	let a = 0;
	var b = 0;
	export function setModule() {
		a = b = 1;
	}
</script>

<script>
	let c, d = 1;
	var e;
	let { f, g: [h = 1, ...i] } = { g: [] };
	{
		var j = 1;
	}
	export function set() {
		a = c = d = e = f = h = i = j = 1;
	}
</script>

{a}{b}{c}{d}{e}{f}{h}{i}{j}
