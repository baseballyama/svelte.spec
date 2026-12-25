<p>{#each [{}] as { count = (n) => (n > 0 ? 1 + count(n - 1) : 0) }}{count(3)}{/each}</p>
