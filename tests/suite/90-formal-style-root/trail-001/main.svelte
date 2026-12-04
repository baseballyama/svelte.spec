<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p class="a" slot="x">t</p>{#if on}{#if off}<div class="a">t</div>{:else}<span class="a">t</span>t{/if}{/if}<p>t</p></Child><p>t</p><p>t</p><p>t</p><i class="probe"></i>

<style>
	p :root {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
