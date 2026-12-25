<script lang="ts"></script>

{#snippet f<T extends () => void, U = (a: T) => void>(a: T, b: number = 2)}<p>{typeof a} {b}</p>{/snippet}{@render f(() => {})}