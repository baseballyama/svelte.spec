<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p class="c" slot="x">t</p>{#if on}t<span class="c">t</span>{/if}</Child><p class="a">t</p><i class="probe"></i>

<style>
	.c + :root {
		border-top-style: dotted;
	}
	b .a + :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
