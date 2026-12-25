<script lang="ts"></script>

{#snippet f<T, U extends Array<T> = T[]>(a: T, { b }: { b: U }, c?: Map<T, U>)}<p>{a} {b.length} {typeof c}</p>{/snippet}{@render f(1, { b: [2, 3] })}