{#snippet s()}<p>x</p>{/snippet}
<div>{@render s()}</div>
<style>
div p { color: red; }
div > p { color: red; }
</style>
