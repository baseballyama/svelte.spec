<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b slot="x">t</b>t</Child><div>{#each [1] as _}<i class="c">t</i>{#if on}<span class="a">t</span>{:else}t<i class="a">t</i>{/if}{:else}t{/each}</div><i class="probe"></i>

<style>
	b + div {
		border-top-style: dotted;
	}
	b ~ .c + .c {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
