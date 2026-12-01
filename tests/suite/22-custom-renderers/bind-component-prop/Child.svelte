<svelte:options customRenderer="./renderer.js" />
<script>let { value = $bindable() } = $props(); export function inc() { value += 1; }</script>
<c onclick={inc}>{value}</c>
