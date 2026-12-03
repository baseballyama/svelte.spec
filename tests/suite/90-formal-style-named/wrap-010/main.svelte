<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b slot="x">t</b><i>t</i></Child>t{#if on}{#if on}{#if on}<div class="a">t</div><i class="c">t</i>{:else}<i class="a">t</i><div class="a">t</div>{/if}<i class="c">t</i>{/if}{:else}t{/if}<i class="probe"></i>

<style>
	i + div {
		border-top-style: dotted;
	}
	div + .c {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
