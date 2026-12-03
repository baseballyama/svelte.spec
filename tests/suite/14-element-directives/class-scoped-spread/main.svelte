<script lang="ts">
	let on = $state(true);
	let cls = $state('foo');
</script>

<button onclick={() => (on = !on)}>toggle</button>
<button onclick={() => (cls = 'baz')}>change</button>
<div class:bar={on} {...{ class: cls }}></div>

<style>
	.foo {
		color: red;
	}
	.bar {
		background: blue;
	}
</style>
